-- Prove2me | Theorems.hex_6f.hex_03.Thm_GlobalTheory_Proof_AbsNormSplitPlace_plc_eq_absNorm
-- name    : GlobalTheory.Proof.AbsNormSplitPlace.plc_eq_absNorm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:39:03.635477+00:00
-- url     : https://prove2.me/theorems/6f03ffb9-74e6-59cb-a844-a7a4380a29b9
-- title:
--   Abs Norm Split Place: plc eq abs Norm
-- statement:
--   The Abs Norm Split Place construction uses the plc eq abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AbsNormSplitPlace.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AbsNormSplitPlace.lean#L31-L37

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Definitions.hex_33.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.AbsNormSplitPlace
open GlobalTheory.Proof.NarrowJetMoments

theorem GlobalTheory.Proof.AbsNormSplitPlace.plc_eq_absNorm {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    (hl : (Ideal.absNorm v.asIdeal).Prime) : ringChar (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by sorry
