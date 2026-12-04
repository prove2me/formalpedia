-- Prove2me | Theorems.hex_b9.hex_b9.Thm_GlobalTheory_PhaseRational_eq_of_out
-- name    : GlobalTheory.PhaseRational.eq_of_out
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:13:25.73314+00:00
-- url     : https://prove2.me/theorems/b9b9d068-3d59-530e-956f-6b3f2ae4789a
-- title:
--   Phase Rational: eq of out
-- statement:
--   The Phase Rational construction uses the eq of out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGroupActsByLiftTranslationPrincipalType.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGroupActsByLiftTranslationPrincipalType.lean#L22-L30

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SecBCAndCuspBC
import Definitions.hex_37.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ActLevAndActBC
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.PhaseRational
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.PhaseRational.eq_of_out {V : HSp D} {F F' : GA D V → ℂ} (hF : ∀ γ ∈ GQ V, ∀ g, F (γ * g) = F g)
    (hF' : ∀ γ ∈ GQ V, ∀ g, F' (γ * g) = F' g) (h : ∀ q : AutQ V, F q.out = F' q.out) (g : GA D V) : F g = F' g := by sorry
