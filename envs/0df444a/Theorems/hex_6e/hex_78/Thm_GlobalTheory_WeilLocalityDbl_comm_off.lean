-- Prove2me | Theorems.hex_6e.hex_78.Thm_GlobalTheory_WeilLocalityDbl_comm_off
-- name    : GlobalTheory.WeilLocalityDbl.comm_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:42.292055+00:00
-- url     : https://prove2.me/theorems/6e78c123-e8fd-5eee-a662-e369db5b406a
-- title:
--   Weil Locality Dbl: comm off
-- statement:
--   The Weil Locality Dbl construction uses the comm off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilRepresentationLocalityFinitePlace.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilRepresentationLocalityFinitePlace.lean#L18-L41

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_7e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupWPairVW
import Definitions.hex_95.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryCommutingHeisenbergActsFibrewiseStatement
import Definitions.hex_40.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMemStatement
import Definitions.hex_1a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictFinitePlaceMemSchwartzBruhStatement
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Definitions.hex_ba.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlaceStatement
import Definitions.hex_fb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilRepresentationLocalityFinitePlace
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e3.hex_ab.Thm_GlobalTheory_WeilLocalityW_comm_off

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.WeilLocalityDbl

theorem GlobalTheory.WeilLocalityDbl.comm_off {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
    (B : Base F E) (G : Geo σ a a')
    (dd : Darboux (symp (cA σ) (-1) (incM F G.V'.J) (dbl (incM F G.W.J))) (Fin a' × Fin (a + a') ⊕ Fin a' × Fin (a + a')))
    (omd : UG (cA σ) (dbl (incM F G.W.J)) →* Module.End ℂ (((Fin a' × Fin (a + a') ⊕ Fin a' × Fin (a + a')) → AF F) → ℂ))
    (hW : IsUSplitting (adeleClass F) B.ψ dd (actB (cA σ)) omd)
    (v : Pl F) (g : UG (cA σ) (dbl (incM F G.W.J))) (hg : At (evFin F v) (GlobalTheory.InertDbl.matD g - 1))
    (u : AF F) (hu : evFin F v u = 0) (p q : (Fin a' × Fin (a + a') ⊕ Fin a' × Fin (a + a')) → AF F)
    (Φ : ((Fin a' × Fin (a + a') ⊕ Fin a' × Fin (a + a')) → AF F) → ℂ)
    (hΦ : Φ ∈ GlobalTheory.WeilM.schA F (Fin a' × Fin (a + a') ⊕ Fin a' × Fin (a + a'))) :
      omd g (GlobalTheory.WeilM.schr B.ψ (u • p, u • q) Φ) = GlobalTheory.WeilM.schr B.ψ (u • p, u • q) (omd g Φ) := by sorry
