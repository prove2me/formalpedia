-- Prove2me | Theorems.hex_4c.hex_38.Thm_GlobalTheory_MtInProd_cut_map_compAt
-- name    : GlobalTheory.MtInProd.cut_map_compAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:56:33.989222+00:00
-- url     : https://prove2.me/theorems/4c381831-75cc-5869-bc05-a6773119fb66
-- title:
--   Mt In Prod: cut map comp At
-- statement:
--   The Mt In Prod construction uses the cut map comp At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsProdLevelStdFrameTwoBlockUnipotentLevel.lean#L143-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsProdLevelStdFrameTwoBlockUnipotentLevel.lean#L143-L147

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProdLevelStdFrameTwoBlockUnipotentLevel
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtInProd
open ReciprocityTheory.Aut
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.MtInProd.cut_map_compAt {e : AL L} (he : e * e = e) (hc : conjAL L e = e) (g : GA L n)
    (w : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) :
    ((cutGA he hc g).1 : Matrix (Fin n) (Fin n) (AL L)).map (compAt L w) =
      cutMat (compAt L w e) ((g.1 : Matrix (Fin n) (Fin n) (AL L)).map (compAt L w)) := by sorry
