-- Prove2me | Theorems.hex_c8.hex_9b.Thm_Formalism_MainNotions_J_sg_eq_zero
-- name    : Formalism.MainNotions.J.sg_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:25.710657+00:00
-- url     : https://prove2.me/theorems/c89bb00b-c804-530c-82d8-5079b1ad0b30
-- title:
--   J: sg eq zero
-- statement:
--   The J construction uses the sg eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L431-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L431-L446

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN

theorem Formalism.MainNotions.J.sg_eq_zero (D : D7) (L : SizeData₂ D) (hZ : L.ZeroAbove) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (h1 : L.sc.X'' D.R.n < (D.what₂.places.resChar w : ℝ))
    (h2 : D.what₂.places.resChar w ≠ (D.mem u).A.T)
    (h3 : D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ))
    (h4 : D.what₂.places.resChar w ≠ D.host.d)
    (h5 : ¬ D.what₂.places.resChar w ∣ (D.mem u).C.DGam) : L.sg u w = 0 := by sorry
