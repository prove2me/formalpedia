-- Prove2me | Theorems.hex_c1.hex_14.Thm_Formalism_L2_GlobalTheoryTheory_Br_coPTS_Pt_eq_brTen_coMTS
-- name    : Formalism.L2.GlobalTheoryTheory.Br.coPTS_Pt_eq_brTen_coMTS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:10:12.137011+00:00
-- url     : https://prove2.me/theorems/c11481bd-404c-5105-9946-e645329a37bd
-- title:
--   Br: co PTS Pt eq br Ten co MTS
-- statement:
--   The Br construction uses the co PTS Pt eq br Ten co MTS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ArchimedeanSignatureMatchingOfTrivialBranchingSymm.lean#L122-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/ArchimedeanSignatureMatchingOfTrivialBranchingSymm.lean#L122-L145

import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_c5.hex_90.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ArchimedeanSignatureMatchingOfTrivialBranchingSymm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix MvPolynomial NumberField
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem Formalism.L2.GlobalTheoryTheory.Br.coPTS_Pt_eq_brTen_coMTS (Tf : FormsTiedSym D u Ch chOf) (hB : IsUnit (bZ u Tf.til.z0).det) (hL : LowerMapTieSym Tf) (φ : Fn D u D.R.m)
    (c : (D.fm u).clsP) (P : MvPolynomial (D.what₂.Tau × Fin (D.R.N D.R.m) × Fin (D.R.N D.R.m)) ℂ)
    (hP : P ∈ Formalism.L2.Forms.CSpan ((D.fm u).lam D.R.m))
    (hv : ∀ s, Tf.eWz ((D.mem u).P.evz φ) c s =
      fnOf _ (shiftOf (lamT u D.R.m)) (mZ u Tf.til.z0) P ((Tf.val D.R.m le_rfl (Or.inr rfl)).eY s)) (w : D.what₂.places.Pl) :
    coPTS Tf (fun _ _ => 1) w (Pt D u φ) c = Formalism.L2.Ker.brTen D u (coMTS Tf (fun _ _ => 1) w c (φ ((D.fm u).til c))) := by sorry
