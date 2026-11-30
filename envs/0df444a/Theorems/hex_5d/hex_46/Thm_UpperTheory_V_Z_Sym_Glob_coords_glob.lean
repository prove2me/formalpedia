-- Prove2me | Theorems.hex_5d.hex_46.Thm_UpperTheory_V_Z_Sym_Glob_coords_glob
-- name    : UpperTheory.V.Z.Sym.Glob.coords_glob
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:22:43.390665+00:00
-- url     : https://prove2.me/theorems/5d4666e2-13a3-58c7-9eb0-ba53b1c2afc8
-- title:
--   Glob: coords glob
-- statement:
--   The Glob construction uses the coords glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSStab.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSStab.lean#L31-L37

import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F]
variable {Δ : F}

theorem UpperTheory.V.Z.Sym.Glob.coords_glob {a : Lsq F Δ} (h : ∀ v : Pl F, IsIntegral (Ov v) (lmap (cv v) Δ a)) {m : ℕ} (hm : IsIntegral ℤ ((m : F) * Δ)) :
    IsIntegral ℤ (2 * m * Δ * a.re) ∧ IsIntegral ℤ (2 * m * Δ * a.im) := by sorry
