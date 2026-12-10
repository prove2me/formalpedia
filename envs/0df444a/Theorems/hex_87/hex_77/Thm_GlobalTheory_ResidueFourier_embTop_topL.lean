-- Prove2me | Theorems.hex_87.hex_77.Thm_GlobalTheory_ResidueFourier_embTop_topL
-- name    : GlobalTheory.ResidueFourier.embTop_topL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:10:04.300091+00:00
-- url     : https://prove2.me/theorems/8777b406-3afe-5014-994c-4dafffc82c67
-- title:
--   Residue Fourier: emb Top top L
-- statement:
--   The Residue Fourier construction uses the emb Top top L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueMatrixDatumFourierExpansionGaussSum.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueMatrixDatumFourierExpansionGaussSum.lean#L85-L89

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixGaussSumSingularAndInvertible
import Definitions.hex_69.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueMatrixDatumFourierExpansionGaussSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.ResidueFourier
variable {k : Type} [Field k] [Fintype k]
omit [Fintype k]

theorem GlobalTheory.ResidueFourier.embTop_topL {n r : ℕ} {u : Matrix (Fin n) (Fin r) k} (hu : LowZero r u) : embTop n (topL r u) = u := by sorry
