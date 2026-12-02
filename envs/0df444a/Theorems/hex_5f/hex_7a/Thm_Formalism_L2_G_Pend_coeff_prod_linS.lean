-- Prove2me | Theorems.hex_5f.hex_7a.Thm_Formalism_L2_G_Pend_coeff_prod_linS
-- name    : Formalism.L2.G.Pend.coeff_prod_linS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:35:38.398173+00:00
-- url     : https://prove2.me/theorems/5f7af07b-f26e-59d3-88df-c87e450224bd
-- title:
--   Pend: coeff prod lin S
-- statement:
--   The Pend construction uses the coeff prod lin S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L193-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/SuccMulSuccSubOneDivSucc.lean#L193-L204

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open MvPolynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S] {K : Type} [Field K] [Algebra K S]
variable (Lk : σ → σ → K)

theorem Formalism.L2.G.Pend.coeff_prod_linS (m n : σ →₀ ℕ) :
    algebraMap K S (MvPowerSeries.coeff n (m.prod fun s e => linS Lk s ^ e)) =
      coeff n (aeval (linP fun x y => algebraMap K S (Lk x y)) (monomial m (1 : S))) := by sorry
