-- Prove2me | Theorems.hex_da.hex_55.Thm_P2M_GlobalTheory_ThetaMove_localization_localization__5471508aaba0
-- name    : P2M_GlobalTheory_ThetaMove_localization_localization__5471508aaba0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:55:38.527084+00:00
-- url     : https://prove2.me/theorems/da550221-8fdb-599e-8e8a-1dce9717afa0
-- title:
--   P2 M Global Theory Theta Move localization localization  5471508aaba0: P2 M Global Theory Theta Move localization localization  5471508aaba0
-- statement:
--   The P2 M Global Theory Theta Move localization localization  5471508aaba0 construction uses the P2 M Global Theory Theta Move localization localization  5471508aaba0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EmbHInjective.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EmbHInjective.lean#L40-L44

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W]

theorem P2M_GlobalTheory_ThetaMove_localization_localization__5471508aaba0 (Q : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) W) :
    localization₂ Q.asIdeal (localization₂ Q.asIdeal M) = localization₂ Q.asIdeal M := by sorry

alias «GlobalTheory».«ThetaMove».«localization_localization₂» := P2M_GlobalTheory_ThetaMove_localization_localization__5471508aaba0
