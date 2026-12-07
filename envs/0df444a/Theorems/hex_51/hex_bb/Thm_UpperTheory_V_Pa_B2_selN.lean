-- Prove2me | Theorems.hex_51.hex_bb.Thm_UpperTheory_V_Pa_B2_selN
-- name    : UpperTheory.V.Pa.B2.selN
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:00:00.687541+00:00
-- url     : https://prove2.me/theorems/51bb321a-49c1-532b-b881-254bbc1dd384
-- title:
--   B2: sel N
-- statement:
--   The B2 construction uses the sel N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/ExistsCore.lean#L385-L453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/ExistsCore.lean#L385-L453

import Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
import Definitions.hex_8f.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_OdKill
import Definitions.hex_a1.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlProps
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_FinAm
import Definitions.hex_7c.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CentraliserRank
import Definitions.hex_7d.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ExistsCore
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2

theorem UpperTheory.V.Pa.B2.selN :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (n : ℕ) (x : NP G0.frame n) (al : Fin T.q → Fin n → x.A), (∀ g : G0.G₀, (g : G0.Γ) ∈ PL l T.H.toSubgroup → x.ρ g = 1) → T.Eig x al → ∃ C : ℕ, ∀ m, ∀ᶠ N in atTop, ∀ e ≤ m, ∀ (D : Dat x.A (plOf (T.GN N))) (D0 : Dat x.A (plOf G0)), IsOd (T.h N) x (x.Am e) D → IsOd (Glob.Hom.refl G0) x (x.Am e) D0 → Finite (H1 D0.M.ρ) → Nat.card D.Sel ≤ Nat.card D0.Sel * Nat.card x.K ^ C := by sorry
