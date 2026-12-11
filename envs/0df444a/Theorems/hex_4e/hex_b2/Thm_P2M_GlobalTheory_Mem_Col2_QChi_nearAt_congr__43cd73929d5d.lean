-- Prove2me | Theorems.hex_4e.hex_b2.Thm_P2M_GlobalTheory_Mem_Col2_QChi_nearAt_congr__43cd73929d5d
-- name    : P2M_GlobalTheory_Mem_Col2_QChi_nearAt_congr__43cd73929d5d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:46:05.687049+00:00
-- url     : https://prove2.me/theorems/4eb2630e-a147-5bbf-9630-8b49b9d5a91e
-- title:
--   P2 M Global Theory Mem Col2 QChi near At congr  43cd73929d5d: P2 M Global Theory Mem Col2 QChi near At congr  43cd73929d5d
-- statement:
--   The P2 M Global Theory Mem Col2 QChi near At congr  43cd73929d5d construction uses the P2 M Global Theory Mem Col2 QChi near At congr  43cd73929d5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMidLevOfMem.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMidLevOfMem.lean#L20-L21

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NearPair
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMidLevOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.QChi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ} {P : HeightOneSpectrum (𝓞 E)}

theorem P2M_GlobalTheory_Mem_Col2_QChi_nearAt_congr__43cd73929d5d {n : ℕ} {x x' : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)} {g g' : GL (Fin N) E}
    (h : GlobalTheory.TwU.NearAt P n x g) (hx : x = x') (hg : g = g') : GlobalTheory.TwU.NearAt P n x' g' := by sorry

alias «GlobalTheory».«Mem».«Col2».«QChi».«nearAt_congr'» := P2M_GlobalTheory_Mem_Col2_QChi_nearAt_congr__43cd73929d5d
