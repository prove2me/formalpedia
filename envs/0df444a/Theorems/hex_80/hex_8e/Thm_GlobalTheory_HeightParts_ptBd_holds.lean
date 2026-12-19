-- Prove2me | Theorems.hex_80.hex_8e.Thm_GlobalTheory_HeightParts_ptBd_holds
-- name    : GlobalTheory.HeightParts.ptBd_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:52:37.257804+00:00
-- url     : https://prove2.me/theorems/808e7eba-7ee2-5ce0-9a47-64d5bb9a8314
-- title:
--   Height Parts: pt Bd holds
-- statement:
--   The Height Parts construction uses the pt Bd holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointBoundStatement.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointBoundStatement.lean#L27-L36

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_6a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCoordLat
import Definitions.hex_99.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeReadBoundStatement
import Definitions.hex_f3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeSemiFibrationExistsStatement
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_ee.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt
  GlobalTheory.HeightParts
open GlobalTheory GlobalTheory.HeightParts

theorem GlobalTheory.HeightParts.ptBd_holds : Hypotheses2 → HypothesesH → GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraMaps.TorusSaturated → PtBd := by sorry
