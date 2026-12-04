-- Prove2me | Theorems.hex_78.hex_d9.Thm_GlobalTheory_GlueSpan_glue_rules
-- name    : GlobalTheory.GlueSpan.glue_rules
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:04:36.011021+00:00
-- url     : https://prove2.me/theorems/78d9fac4-86a7-5486-a560-4a2463a71104
-- title:
--   Glue Span: glue rules
-- statement:
--   The Glue Span construction uses the glue rules property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEvalAtNeZero.lean#L15-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEvalAtNeZero.lean#L15-L79

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RdIndepOfLawsM
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_13.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearRelationSectionsSpanEqStatement
import Definitions.hex_fd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalAtNeZero
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.GlueSpan

theorem GlobalTheory.GlueSpan.glue_rules {K : Type} [Field K] {ι : Type} [Fintype ι]
    (pts : ∀ (S : Type) [CommRing S] [Algebra K S], Type)
    (mapR : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T],
      (S →ₐ[K] T) → pts S → pts T → Prop)
    (borR : ∀ {S : Type} [CommRing S] [Algebra K S], (ι → Sˣ) → pts S → pts S → Prop)
    (ea eb : ι → ℕ) {N : ℕ} (t g : Fin N → Rules pts)
    (ht : ∀ i, t i ∈ secW pts mapR borR eb)
    (hunit : ∀ (p : TRing K) (y : pts p.R), Ideal.span (Set.range fun i => t i p y) = ⊤)
    (hg : ∀ i, g i ∈ secW pts mapR borR (ea + eb)) (hc : ∀ i i', g i * t i' = g i' * t i) :
    ∃ h ∈ secW pts mapR borR ea, ∀ i, h * t i = g i := by sorry
