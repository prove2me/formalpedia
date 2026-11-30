-- Prove2me | Theorems.hex_80.hex_e2.Thm_UpperTheory_V_Z_Sym_Glob_stab_conj_int
-- name    : UpperTheory.V.Z.Sym.Glob.stab_conj_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:22:09.180481+00:00
-- url     : https://prove2.me/theorems/80e2cd5a-9e75-5626-a88a-b085aa3696ff
-- title:
--   Glob: stab conj int
-- statement:
--   The Glob construction uses the stab conj int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L300-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L300-L325

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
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
variable {F : Type} [Field F] [NumberField F] {Δ : F}

theorem UpperTheory.V.Z.Sym.Glob.stab_conj_int {v : Pl F} {d a : Kv v} (g x : U3 d)
    (h1 : ∀ i j, IsIntegral (Ov v) (a • (g : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) i j))
    (h2 : ∀ i j, IsIntegral (Ov v) (a • ((g⁻¹ : U3 d) : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) i j))
    (h : g⁻¹ * x * g ∈ KU (Ov v) d) (i j : Fin 3) :
    IsIntegral (Ov v) ((a * a) • (x : Matrix (Fin 3) (Fin 3) (Lsq (Kv v) d)) i j) := by sorry
