-- Prove2me | Theorems.hex_4c.hex_10.Thm_GlobalTheory_EtaTildeNorm_eq_one
-- name    : GlobalTheory.EtaTildeNorm.eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:56:06.180534+00:00
-- url     : https://prove2.me/theorems/4c10a911-69c4-5e5f-9461-7343a0f41b62
-- title:
--   Eta Tilde Norm: eq one
-- statement:
--   The Eta Tilde Norm construction uses the eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEtaCharacterKillsFiniteIdeleNorm.lean#L22-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEtaCharacterKillsFiniteIdeleNorm.lean#L22-L92

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_b1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEtaCharacterKillsFiniteIdeleNorm
import Theorems.hex_fb.hex_30.Thm_Formalism_L2_Col_Occurs_eq_one
import Theorems.hex_0a.hex_0a.Thm_GlobalTheory_SplitWeil_HasConductor_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaTildeNorm
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.KDVal
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Col2.SplitChar

theorem GlobalTheory.EtaTildeNorm.eq_one (D : D7) (χ : HChar D.host.E) (hχ : IsEtaT D.host χ) (x : (AE D)ˣ) :
    χ.1 (finIdl D (x * sgU D x)) = 1 := by sorry
