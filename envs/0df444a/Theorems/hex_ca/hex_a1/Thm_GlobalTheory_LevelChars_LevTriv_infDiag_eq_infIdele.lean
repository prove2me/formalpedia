-- Prove2me | Theorems.hex_ca.hex_a1.Thm_GlobalTheory_LevelChars_LevTriv_infDiag_eq_infIdele
-- name    : GlobalTheory.LevelChars.LevTriv.infDiag_eq_infIdele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:29:28.021134+00:00
-- url     : https://prove2.me/theorems/caa11bef-6de3-5682-828a-4866da817b90
-- title:
--   Lev Triv: inf Diag eq inf Idele
-- statement:
--   The Lev Triv construction uses the inf Diag eq inf Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharTrivialOnCongruenceUnitIdeles.lean#L124-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharTrivialOnCongruenceUnitIdeles.lean#L124-L135

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_a1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteChars
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_58.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharTrivialOnCongruenceUnitIdeles
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Filter Topology
open GlobalTheory GlobalTheory.LevelChars GlobalTheory.LevelChars.LevTriv
open Neutral.B1 Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.LevelChars.LevTriv.infDiag_eq_infIdele (k : Lˣ) :
    infDiag k = GlobalTheory.HeckeSplit.infIdele L (Units.map (algebraMap L (InfiniteAdeleRing L)).toMonoidHom k) := by sorry
