-- Prove2me | Theorems.hex_5f.hex_87.Thm_UpperTheory_V_Pa_Core_tupPi
-- name    : UpperTheory.V.Pa.Core.tupPi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:56:19.653817+00:00
-- url     : https://prove2.me/theorems/5f875847-a928-55de-81a6-9e25ff4a84b3
-- title:
--   Core: tup Pi
-- statement:
--   The Core construction uses the tup Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/LamComap.lean#L48-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/AnnihilatorBaseChange/LamComap.lean#L48-L97

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_36.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_LamComap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct

theorem UpperTheory.V.Pa.Core.tupPi :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Λ : Lim T) (n : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (r : Resid G0.frame O n) (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (u : Pair r B) (J : Ideal B) (D : ℕ) (A : TWAut u J Unit D T) [IsCO O (Spo A)], ∃ t : Tup Λ A (Spo A), t.D = (u.D.comap (Λ.h.p₀.comp (πo0 Λ))).map (algebraMap B (Spo A)) ∧ (t.ψ = fun v i => pushCh (algebraMap B (Spo A)) (u.ψ v i)) ∧ t.s = algebraMap B (Spo A) (A.b.lam (MvPowerSeries.X (.inl ()))) ∧ (t.U = fun j i => Sp.u _ _ j i) ∧ t.y = fun _ _ => 0 := by sorry
