-- Prove2me | Theorems.hex_77.hex_a0.Thm_Formalism_L2_Col_clS_rp_spec
-- name    : Formalism.L2.Col.clS_rp_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:25:53.146039+00:00
-- url     : https://prove2.me/theorems/77a0118c-cfc5-5daf-b205-ccca64a1c30d
-- title:
--   Col: cl S rp spec
-- statement:
--   The Col construction uses the cl S rp spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L448-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L448-L454

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {K : Type} [Field K] {n' n c : ℕ}

theorem Formalism.L2.Col.clS_rp_spec (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (hp : q.Prime)
    (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = q) {A B : ℕ} {v : E} (hv : IntAt P ((q : E) ^ A * v)) :
    clS_rp P q A B v ∈ LocE.valsQ E q A B ∧ IntAt P ((v - clS_rp P q A B v) / (q : E) ^ B) := by sorry
