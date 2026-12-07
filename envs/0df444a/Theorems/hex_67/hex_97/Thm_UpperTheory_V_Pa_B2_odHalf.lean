-- Prove2me | Theorems.hex_67.hex_97.Thm_UpperTheory_V_Pa_B2_odHalf
-- name    : UpperTheory.V.Pa.B2.odHalf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:37:09.660881+00:00
-- url     : https://prove2.me/theorems/67972323-6400-5489-977a-e50f6d2d1504
-- title:
--   B2: od Half
-- statement:
--   The B2 construction uses the od Half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/OdHalf.lean#L184-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/OdHalf.lean#L184-L304

import Definitions.hex_b1.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_InV
import Definitions.hex_09.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_TyCard
import Definitions.hex_1d.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_OdHalf
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W UpperTheory.V.Pa UpperTheory.V.Pa.B2

theorem UpperTheory.V.Pa.B2.odHalf :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n) (X : Type) [CommRing X] [Algebra x.A X] [Finite X] (D : Dat x.A (plOf G)), l ≠ 2 → IsOd h x X D → Nat.card D.M.X = (Nat.card X ^ (x.a * (n - x.a))) ^ 2 ∧ (∀ γ : G.Γ, G.η γ = -1 → γ * γ = 1 → Nat.card {m : D.M.X // D.M.ρ γ m = m} = Nat.card X ^ (x.a * (n - x.a))) ∧ ∀ v, Nat.card (D.Q (inV G v)).X = Nat.card X ^ (x.a * (n - x.a)) := by sorry
