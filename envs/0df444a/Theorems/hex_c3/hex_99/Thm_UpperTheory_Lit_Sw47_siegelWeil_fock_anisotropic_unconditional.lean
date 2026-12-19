-- Prove2me | Theorems.hex_c3.hex_99.Thm_UpperTheory_Lit_Sw47_siegelWeil_fock_anisotropic_unconditional
-- name    : UpperTheory.Lit.Sw47.siegelWeil_fock_anisotropic_unconditional
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T07:10:54.904661+00:00
-- url     : https://prove2.me/theorems/c3993c7c-0b11-54f4-8d59-aba9ed67765f
-- title:
--   Sw47: siegel Weil fock anisotropic unconditional
-- statement:
--   The Sw47 construction uses the siegel Weil fock anisotropic unconditional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/SiegelWeilFockAnisotropicUnconditional.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/SiegelWeilFockAnisotropicUnconditional.lean#L6-L7

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_8f.hex_05.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_FockAnisoFree
import Definitions.hex_c2.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_SiegelWeilFockAnisotropicUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Sw47

theorem UpperTheory.Lit.Sw47.siegelWeil_fock_anisotropic_unconditional (D : Formalism.BasicNotions.D7) :
    GlobalTheory.BottomRallis.SiegelWeilFockAniso D := by sorry
