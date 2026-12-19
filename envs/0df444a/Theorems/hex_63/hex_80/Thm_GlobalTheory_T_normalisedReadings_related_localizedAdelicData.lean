-- Prove2me | Theorems.hex_63.hex_80.Thm_GlobalTheory_T_normalisedReadings_related_localizedAdelicData
-- name    : GlobalTheory.T.normalisedReadings_related_localizedAdelicData
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T07:06:05.10878+00:00
-- url     : https://prove2.me/theorems/6380f213-b759-579a-ae37-7753f884652b
-- title:
--   T: normalised Readings related localized Adelic Data
-- statement:
--   The T construction uses the normalised Readings related localized Adelic Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalisedReadingsRelatedLocalizedAdelicDataStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalisedReadingsRelatedLocalizedAdelicDataStatement.lean#L7-L8

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedReadingsRelatedLocalizedAdelicData
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Definitions.hex_ab.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedReadingsRelatedLocalizedAdelicDataStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Fin3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normalisedReadings_related_localizedAdelicData : ∀ {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w} (x : St P) (L : LocAll (lay0 (Dof x))) (m : Moved (oL x L)), m.z = datL x L → m.Coh → ∀ (s : Side0 (oL x L)) (r : ReadPk m s), r.Pin → ∀ Y : YT x L s.p0, HEq Y r.Y → YRel L Y := by sorry
