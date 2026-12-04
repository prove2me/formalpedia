-- Prove2me | Theorems.hex_c6.hex_02.Thm_GlobalTheory_Mem_DefiniteMeasure_exists_level
-- name    : GlobalTheory.Mem.DefiniteMeasure.exists_level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:18:15.157306+00:00
-- url     : https://prove2.me/theorems/c6023f41-adff-5562-b481-bbd6101afa0e
-- title:
--   Definite Measure: exists level
-- statement:
--   The Definite Measure construction uses the exists level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsMeasDef.lean#L20-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsMeasDef.lean#L20-L61

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_0c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupRealPointsEquivPiIndefiniteUnitary
import Definitions.hex_a9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCMFamHost
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitaryAdelicVolumeMeasure
import Definitions.hex_11.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqDefiniteCompact
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_f8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsMeasDef
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DefiniteMeasure
open Formalism.IndefR.Lev GlobalTheory.Mem.VolExists

theorem GlobalTheory.Mem.DefiniteMeasure.exists_level (D : D7) (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D))
    (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank)
    (e0 : GA D V ≃ₜ* HA (Ainf D.host.F) D.sp.cm.sig V.gram × HA (GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.sp.cm.sig V.gram)
    (hf : ∀ h, HA.mat (GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.sp.cm.sig V.gram (e0 h).2 = finHom V h)
    (hi : ∀ h, HA.mat (Ainf D.host.F) D.sp.cm.sig V.gram (e0 h).1 = infHom V h) :
    ∃ K : Subgroup (HA (GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.sp.cm.sig V.gram),
      (∀ h : GA D V, (e0 h).2 ∈ K ↔ finE V h ∈ lev D.sp.cm V.gram β L) ∧
      IsOpen (K : Set (HA (GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.sp.cm.sig V.gram)) ∧
      IsCompact (K : Set (HA (GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.sp.cm.sig V.gram)) := by sorry
