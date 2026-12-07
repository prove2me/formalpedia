-- Prove2me | Theorems.hex_68.hex_9f.Thm_GlobalTheory_T_soDecay_of_prints_of_soDecayUnif
-- name    : GlobalTheory.T.soDecay_of_prints_of_soDecayUnif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:00:52.858723+00:00
-- url     : https://prove2.me/theorems/689f9a45-b517-5a70-b98c-47f5d1c4e210
-- title:
--   T: so Decay of prints of so Decay Unif
-- statement:
--   The T construction uses the so Decay of prints of so Decay Unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SoDecayOfUnifStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SoDecayOfUnifStatement.lean#L10-L11

import Mathlib
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnif
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnifStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.soDecay_of_prints_of_soDecayUnif : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThKSoDecay.SoDecayUnif → GlobalTheory.ThK.SoDecay := by sorry
