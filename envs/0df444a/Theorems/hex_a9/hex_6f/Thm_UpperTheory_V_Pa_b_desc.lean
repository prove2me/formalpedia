-- Prove2me | Theorems.hex_a9.hex_6f.Thm_UpperTheory_V_Pa_b_desc
-- name    : UpperTheory.V.Pa.b_desc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:32:35.804146+00:00
-- url     : https://prove2.me/theorems/a96fe05f-4907-5ce1-a318-c3e7e04ea2c9
-- title:
--   Pa: b desc
-- statement:
--   The Pa construction uses the b desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/BDesc.lean#L79-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/BDesc.lean#L79-L103

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_81.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SelDesc
import Definitions.hex_1d.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_BDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.b_desc :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (Q : TWQuot T) (n : ℕ) (x : NP G0.frame n) (k : Kap x) (ρ' : Q.G0'.G₀ →* GL (Fin n) x.A) (hρ : ∀ a, ρ' (Q.g0.p₀ a) = x.ρ a) (κ' : Fin k.g → Q.G0'.G₀ → Matrix (Fin n) (Fin n) x.A) (hκ : ∀ j a, κ' j (Q.g0.p₀ a) = k.κ j a) (D0 : ℕ), x.UnipOn T.H.toSubgroup → (T.B1 k D0 → Q.grp.B1 (k.desc Q.g0 ρ' hρ κ' hκ) D0) ∧ (T.B2 k → Q.grp.B2 (k.desc Q.g0 ρ' hρ κ' hκ)) := by sorry
