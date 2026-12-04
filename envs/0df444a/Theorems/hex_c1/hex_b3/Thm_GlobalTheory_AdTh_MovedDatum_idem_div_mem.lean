-- Prove2me | Theorems.hex_c1.hex_b3.Thm_GlobalTheory_AdTh_MovedDatum_idem_div_mem
-- name    : GlobalTheory.AdTh.MovedDatum.idem_div_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:55:21.393079+00:00
-- url     : https://prove2.me/theorems/c1b3181c-b048-5a1d-b5af-3f3a4998860e
-- title:
--   Moved Datum: idem div mem
-- statement:
--   The Moved Datum construction uses the idem div mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIsometrySignSecond.lean#L100-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIsometrySignSecond.lean#L100-L106

import Mathlib
import Definitions.hex_53.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirstStatement
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevelStatement
import Definitions.hex_6b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointSmulIntegralOfFourierCoeffNeZeroStatement
import Definitions.hex_9b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubIdempotentSmulMemLatticeStatement
import Definitions.hex_8e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentSumConjSumOrthogonalDvdStatement
import Definitions.hex_94.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicMatrixMemLatticeOfColumnsStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignSecond
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.MovedDatum
variable {D : D7}

theorem GlobalTheory.AdTh.MovedDatum.idem_div_mem {e : AE D} {P : Finset (Formalism.L2.DIV.Pl D.host.E)} (he : IsIdemSum e P) (s : 𝓞 D.host.E)
    (hs : ∀ PP ∈ P, s ∉ PP.asIdeal) : finPart D (e * incA D (s : D.host.E)⁻¹) ∈ intAE D := by sorry
