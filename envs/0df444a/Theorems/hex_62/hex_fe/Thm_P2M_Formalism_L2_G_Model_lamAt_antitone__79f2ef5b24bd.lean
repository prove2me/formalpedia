-- Prove2me | Theorems.hex_62.hex_fe.Thm_P2M_Formalism_L2_G_Model_lamAt_antitone__79f2ef5b24bd
-- name    : P2M_Formalism_L2_G_Model_lamAt_antitone__79f2ef5b24bd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:34:55.148756+00:00
-- url     : https://prove2.me/theorems/62fefe78-f8f5-4195-9cdb-d1da6cb6781b
-- title:
--   P2 M Formalism L2 G Model lam At antitone  79f2ef5b24bd: P2 M Formalism L2 G Model lam At antitone  79f2ef5b24bd
-- statement:
--   The P2 M Formalism L2 G Model lam At antitone  79f2ef5b24bd construction uses the P2 M Formalism L2 G Model lam At antitone  79f2ef5b24bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AdmissibleModel/WeylDim.lean#L330-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AdmissibleModel/WeylDim.lean#L330-L338

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases

theorem P2M_Formalism_L2_G_Model_lamAt_antitone__79f2ef5b24bd {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hdom : IsDominant lam0) (s : Fin n') :
    Antitone (lamAt lam0 s) := by sorry

alias «Formalism».«L2».«G».«Model».«lamAt_antitone'» := P2M_Formalism_L2_G_Model_lamAt_antitone__79f2ef5b24bd
