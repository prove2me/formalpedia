-- Prove2me | Theorems.hex_d7.hex_bc.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_loc_div
-- name    : PI.UnitaryGroupMassFormula.BetaModX.Iota.loc_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:52:48.582786+00:00
-- url     : https://prove2.me/theorems/d7bc515a-ad3d-5c9c-a603-109dada02e02
-- title:
--   Iota: loc div
-- statement:
--   The Iota construction uses the loc div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L176-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L176-L214

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX PI.UnitaryGroupMassFormula.BetaModX.Iota
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.BetaModX.Iota.loc_div (Λ : Submodule (𝓞 E) S.V) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (g : ℕ) {T T' : E}
    (F : LFlag S r T) (F' : LFlag S r T') (hadm : IsAdmissible Λ g F F') (w : S.V) (hwΛ : w ∈ Λ)
    (hwo : w ∈ orth S (Xsp F')) (P : HeightOneSpectrum (𝓞 E)) (hgP : (g : 𝓞 E) ∈ P.asIdeal) (b : Fin r) :
    S.hT w (F.fl.e b) ∈ (haveI := P.isPrime;
      Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Submodule.span (𝓞 E) {((g : 𝓞 E) : E)})) := by sorry
