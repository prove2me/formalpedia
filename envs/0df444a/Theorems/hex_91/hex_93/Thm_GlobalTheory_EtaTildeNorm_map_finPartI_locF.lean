-- Prove2me | Theorems.hex_91.hex_93.Thm_GlobalTheory_EtaTildeNorm_map_finPartI_locF
-- name    : GlobalTheory.EtaTildeNorm.map_finPartI_locF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:55:59.057054+00:00
-- url     : https://prove2.me/theorems/91931dfe-b80d-55af-8d7e-8abfa08e584f
-- title:
--   Eta Tilde Norm: map fin Part I loc F
-- statement:
--   The Eta Tilde Norm construction uses the map fin Part I loc F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEtaCharacterKillsFiniteIdeleNorm.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedEtaCharacterKillsFiniteIdeleNorm.lean#L14-L20

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_b1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEtaCharacterKillsFiniteIdeleNorm
import Theorems.hex_94.hex_aa.Thm_GlobalTheory_Mem_KerDet_map_finPartI_locF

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

theorem GlobalTheory.EtaTildeNorm.map_finPartI_locF {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L] (χ : HChar L)
    (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) : χ.1 (finPartI L (locF F v k)) = χ.resFin v k := by sorry
