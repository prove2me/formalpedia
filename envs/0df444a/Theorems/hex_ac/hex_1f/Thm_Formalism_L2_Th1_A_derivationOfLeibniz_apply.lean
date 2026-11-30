-- Prove2me | Theorems.hex_ac.hex_1f.Thm_Formalism_L2_Th1_A_derivationOfLeibniz_apply
-- name    : Formalism.L2.Th1.A.derivationOfLeibniz_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:47:20.957+00:00
-- url     : https://prove2.me/theorems/ac1f85f2-47bf-5459-ba56-782c6a170412
-- title:
--   A: derivation Of Leibniz apply
-- statement:
--   The A construction uses the derivation Of Leibniz apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/Laurent.lean#L186-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/Laurent.lean#L186-L190

import Definitions.hex_94.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementT
import Definitions.hex_8c.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_Laurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
variable {R : Type u} [CommRing R]

theorem Formalism.L2.Th1.A.derivationOfLeibniz_apply {k A M : Type*} [CommSemiring k] [CommSemiring A]
    [AddCommGroup M] [Algebra k A] [Module A M] [Module k M] (D : A → M)
    (hadd : ∀ a b, D (a + b) = D a + D b) (hsmul : ∀ (r : k) (a : A), D (r • a) = r • D a)
    (hmul : ∀ a b, D (a * b) = a • D b + b • D a) (a : A) :
    derivationOfLeibniz D hadd hsmul hmul a = D a := by sorry
