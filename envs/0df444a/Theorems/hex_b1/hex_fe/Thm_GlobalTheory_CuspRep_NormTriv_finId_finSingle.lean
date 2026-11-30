-- Prove2me | Theorems.hex_b1.hex_fe.Thm_GlobalTheory_CuspRep_NormTriv_finId_finSingle
-- name    : GlobalTheory.CuspRep.NormTriv.finId_finSingle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:05:21.753628+00:00
-- url     : https://prove2.me/theorems/b1fe9ca9-c1b4-56eb-b479-4f7525caf071
-- title:
--   Norm Triv: fin Id fin Single
-- statement:
--   The Norm Triv construction uses the fin Id fin Single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCsdOfCharOfRes.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCsdOfCharOfRes.lean#L19-L25

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.Mem.Chr
open GlobalTheory.FrobDense
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.NormTriv
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CuspRep.NormTriv.finId_finSingle (v : HeightOneSpectrum (𝓞 L)) (x : (v.adicCompletion L)ˣ) :
    finId L (Units.map (Neutral.B1.finiteSingle L v) x) = localIdele L v x := by sorry
