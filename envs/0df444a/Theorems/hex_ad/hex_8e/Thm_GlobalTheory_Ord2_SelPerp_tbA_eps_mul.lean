-- Prove2me | Theorems.hex_ad.hex_8e.Thm_GlobalTheory_Ord2_SelPerp_tbA_eps_mul
-- name    : GlobalTheory.Ord2.SelPerp.tbA_eps_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:27:15.254877+00:00
-- url     : https://prove2.me/theorems/ad8ec522-52a5-5332-8432-b38a27550ebb
-- title:
--   Sel Perp: tb A eps mul
-- statement:
--   The Sel Perp construction uses the tb A eps mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlanePairingEquivariantTwistCartierDual.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlanePairingEquivariantTwistCartierDual.lean#L10-L20

import Mathlib
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlanePairingEquivariantTwistCartierDual
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_66.hex_40.Thm_GlobalTheory_NormSum_VacInt_eps_mem
import Theorems.hex_7b.hex_b7.Thm_GlobalTheory_Ord2_CupCob_eps_mem
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.SelPerp
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.Ord2.SelPerp.tbA_eps_mul (c : Coef l) (n : ℕ) (s : G ℚ Ω) (u : Qn c n) :
    tbA c n (red c n ⟨eps l s, CupCob.eps_mem c s⟩ * u) =
      ((cycMod ℚ Ω l n s : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) * tbA c n u := by sorry
