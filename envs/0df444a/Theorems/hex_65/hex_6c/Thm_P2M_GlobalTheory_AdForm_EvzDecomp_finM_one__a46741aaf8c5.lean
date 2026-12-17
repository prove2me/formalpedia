-- Prove2me | Theorems.hex_65.hex_6c.Thm_P2M_GlobalTheory_AdForm_EvzDecomp_finM_one__a46741aaf8c5
-- name    : P2M_GlobalTheory_AdForm_EvzDecomp_finM_one__a46741aaf8c5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:07:15.992947+00:00
-- url     : https://prove2.me/theorems/656c30d3-8146-5be2-929f-7fe069ec67f8
-- title:
--   P2 M Global Theory Ad Form Evz Decomp fin M one  a46741aaf8c5: P2 M Global Theory Ad Form Evz Decomp fin M one  a46741aaf8c5
-- statement:
--   The P2 M Global Theory Ad Form Evz Decomp fin M one  a46741aaf8c5 construction uses the P2 M Global Theory Ad Form Evz Decomp fin M one  a46741aaf8c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemGinfCOfFinM.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemGinfCOfFinM.lean#L30-L36

import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_43.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMulStatement
import Definitions.hex_d5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousPf
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveCompactLevelInvariant
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MoveDownLevelPrimeAdelicFactorisation
import Definitions.hex_7e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastAllTranspose
import Definitions.hex_38.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastGroupEmbeddingRealComponentsBlockForm
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_e2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemGinfCOfFinM
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.EvzDecomp

theorem P2M_GlobalTheory_AdForm_EvzDecomp_finM_one__a46741aaf8c5 {D : D7} (V : HSp D) {n : ℕ} (hn : V.rank = n) : finM V hn (1 : GA D V) = 1 := by sorry

alias «GlobalTheory».«AdForm».«EvzDecomp».«finM_one'» := P2M_GlobalTheory_AdForm_EvzDecomp_finM_one__a46741aaf8c5
