-- Prove2me | Theorems.hex_9b.hex_6d.Thm_GlobalTheory_ThetaMove_VolumePos_relIndex_localized_ne_zero
-- name    : GlobalTheory.ThetaMove.VolumePos.relIndex_localized_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:42:56.537746+00:00
-- url     : https://prove2.me/theorems/9b6da41d-350c-55a1-9987-80cbbb5a2fbf
-- title:
--   Volume Pos: rel Index localized ne zero
-- statement:
--   The Volume Pos construction uses the rel Index localized ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexLocPNeZero.lean#L31-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelIndexLocPNeZero.lean#L31-L50

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerOComponents
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
open GlobalTheory GlobalTheory.ThetaMove GlobalTheory.ThetaMove.VolumePos
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W]

theorem GlobalTheory.ThetaMove.VolumePos.relIndex_localized_ne_zero (P : HeightOneSpectrum (𝓞 E)) {M₀ M : Submodule (𝓞 E) W} (h₀ : Full M₀) (h : Full M) (hM : M.FG) :
    (localization₂ P.asIdeal M₀).toAddSubgroup.relIndex (localization₂ P.asIdeal M).toAddSubgroup ≠ 0 := by sorry
