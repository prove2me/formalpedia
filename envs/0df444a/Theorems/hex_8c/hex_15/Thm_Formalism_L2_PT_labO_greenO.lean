-- Prove2me | Theorems.hex_8c.hex_15.Thm_Formalism_L2_PT_labO_greenO
-- name    : Formalism.L2.PT.labO_greenO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:23:37.787434+00:00
-- url     : https://prove2.me/theorems/8c159b7c-3258-5c07-98f6-e26150ee645e
-- title:
--   PT: lab O green O
-- statement:
--   The PT construction uses the lab O green O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/PendTie.lean#L86-L92

import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Definitions.hex_33.hex_9b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_IntertwiningIsomorphisms_IsoIffIntertwiningHolds
import Definitions.hex_1c.hex_57.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_PendTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial CategoryTheory
open Formalism Formalism.L2 Formalism.L2.PT
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT Formalism.IrreducibleCountingLemmas.TYPES
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem Formalism.L2.PT.labO_greenO (cv : LabelConv K) (hC : CuspParam K cv) {κ : Type} [Fintype κ] [DecidableEq κ]
    {σ : FDRep ℂ (GL κ K)} {P : K[X]} (hs : Simple σ) (hc : IsCuspidal K σ) (hP : HasCuspLabel cv σ P)
    (hd : 1 ≤ Fintype.card κ) : labO (greenO cv hC) σ = P := by sorry
