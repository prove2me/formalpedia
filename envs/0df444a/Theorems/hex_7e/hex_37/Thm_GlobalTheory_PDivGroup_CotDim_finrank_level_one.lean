-- Prove2me | Theorems.hex_7e.hex_37.Thm_GlobalTheory_PDivGroup_CotDim_finrank_level_one
-- name    : GlobalTheory.PDivGroup.CotDim.finrank_level_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:56:48.045929+00:00
-- url     : https://prove2.me/theorems/7e374bab-cb9c-5312-bca7-ee1b47d97d05
-- title:
--   Cot Dim: finrank level one
-- statement:
--   The Cot Dim construction uses the finrank level one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentDimsLeHeight.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentDimsLeHeight.lean#L29-L34

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_e1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuotiStatement
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFrobeniusKernelIdealLeFrobeniusKernelIdeStatement
import Definitions.hex_81.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMapEqSelfOfInjectiveFiniteHopfStatement
import Definitions.hex_96.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPMemFrobeniusKernelOfVerschiebungEqZeroStatement
import Definitions.hex_2d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusDualAddFinrankKerVerschiebungStatement
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentDimsLeHeight
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDivGroup.CotDim

theorem GlobalTheory.PDivGroup.CotDim.finrank_level_one {p : ℕ} {k : Type} [Field k] (G : PDivGroup p k) :
    Module.finrank k (G.A 1) = p ^ G.height := by sorry
