-- Prove2me | Theorems.hex_7d.hex_f7.Thm_GlobalTheory_GlueSpan_exists_evalAt_ne_zero
-- name    : GlobalTheory.GlueSpan.exists_evalAt_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:03:59.44752+00:00
-- url     : https://prove2.me/theorems/7df7627a-55cf-5c1c-8ea2-4b1645f44df9
-- title:
--   Glue Span: exists eval At ne zero
-- statement:
--   The Glue Span construction uses the exists eval At ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEvalAtNeZero.lean#L93-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEvalAtNeZero.lean#L93-L108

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

theorem GlobalTheory.GlueSpan.exists_evalAt_ne_zero {K : Type} [Field K] (pts : ∀ (S : Type) [CommRing S] [Algebra K S], Type)
    (mapR : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T],
      (S →ₐ[K] T) → pts S → pts T → Prop)
    {N : ℕ} (t : Fin N → Rules pts)
    (hunit : ∀ (p : TRing K) (y : pts p.R), Ideal.span (Set.range fun i => t i p y) = ⊤)
    {S : Type} [CommRing S] [Nontrivial S] [Algebra K S] (y : pts S) (h : FromTest pts mapR y) :
    ∃ i, evalAt pts mapR (t i) y ≠ 0 := by sorry
