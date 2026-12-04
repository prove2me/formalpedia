-- Prove2me | Theorems.hex_bd.hex_5e.Thm_GlobalTheory_LvT_Built_levelPrimeDatum_diamond_invariant
-- name    : GlobalTheory.LvT.Built.levelPrimeDatum_diamond_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:33:48.236091+00:00
-- url     : https://prove2.me/theorems/bd5e9853-bab0-5c5d-8751-761903f0a01d
-- title:
--   Built: level Prime Datum diamond invariant
-- statement:
--   The Built construction uses the level Prime Datum diamond invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DecoratedLatticePointMoveDiamond.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DecoratedLatticePointMoveDiamond.lean#L11-L20

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_c5.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DecoratedLatticePointMoveDiamond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built

theorem GlobalTheory.LvT.Built.levelPrimeDatum_diamond_invariant {E : Type} [Field E] [NumberField E] [StarRing E] (K : Type) [Field K] {n n' : ℕ}
    {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))} (d : DecoSet E n ST SG) (d' : DecoSet E n' ST SG') (P : ST)
    (a : (𝓞 E ⧸ P.1.asIdeal)ˣ) : phiT K (DecoSet.dia1 P a d).1 (DecoSet.dia1 P a d').1 = phiT K d.1 d'.1 := by sorry
