-- Prove2me | Theorems.hex_a1.hex_9c.Thm_P2M_GlobalTheory_DualEigFrame_form_blockDiagonal__b8800c53f4cd
-- name    : P2M_GlobalTheory_DualEigFrame_form_blockDiagonal__b8800c53f4cd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:45.639807+00:00
-- url     : https://prove2.me/theorems/a19c0a23-03d8-5abf-91de-e12c1ae56958
-- title:
--   P2 M Global Theory Dual Eig Frame form block Diagonal  b8800c53f4cd: P2 M Global Theory Dual Eig Frame form block Diagonal  b8800c53f4cd
-- statement:
--   The P2 M Global Theory Dual Eig Frame form block Diagonal  b8800c53f4cd construction uses the P2 M Global Theory Dual Eig Frame form block Diagonal  b8800c53f4cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEigenHodgeMetric.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEigenHodgeMetric.lean#L21-L31

import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
import Definitions.hex_49.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEigenHodgeMetric
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualEigFrame
open Matrix

theorem P2M_GlobalTheory_DualEigFrame_form_blockDiagonal__b8800c53f4cd {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → Type} [∀ t, Fintype (d t)]
    (A : ∀ t, Matrix (d t) (d t) ℂ) (v w : (Σ t, d t) → ℂ) :
    HermFrame.form (blockDiagonal' A) v w =
      ∑ t, HermFrame.form (A t) (fun i => v ⟨t, i⟩) (fun i => w ⟨t, i⟩) := by sorry

alias «GlobalTheory».«DualEigFrame».«form_blockDiagonal'» := P2M_GlobalTheory_DualEigFrame_form_blockDiagonal__b8800c53f4cd
