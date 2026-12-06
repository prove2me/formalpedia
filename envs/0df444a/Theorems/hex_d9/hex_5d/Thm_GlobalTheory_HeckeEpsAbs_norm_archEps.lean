-- Prove2me | Theorems.hex_d9.hex_5d.Thm_GlobalTheory_HeckeEpsAbs_norm_archEps
-- name    : GlobalTheory.HeckeEpsAbs.norm_archEps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:18.917477+00:00
-- url     : https://prove2.me/theorems/d95d2c2c-efef-5d58-a194-6c28e97dac3b
-- title:
--   Hecke Eps Abs: norm arch Eps
-- statement:
--   The Hecke Eps Abs construction uses the norm arch Eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormDifferentEqProd.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormDifferentEqProd.lean#L121-L122

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_f1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLocalGaussSumNormSqEqAbsNormPowStatement
import Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormDifferentEqProd
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.HeckeEpsAbs
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.HeckeEpsAbs.norm_archEps {I : Type} [Fintype I] (n : I → ℤ) : ‖archEps n‖ = 1 := by sorry
