-- Prove2me | Theorems.hex_ce.hex_42.Thm_P2M_GlobalTheory_OneMapRef_finVec_nsmul__f3ec396f033a
-- name    : P2M_GlobalTheory_OneMapRef_finVec_nsmul__f3ec396f033a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:30.1362+00:00
-- url     : https://prove2.me/theorems/ce4239fc-480f-517d-985c-d00b0abcb480
-- title:
--   P2 M Global Theory One Map Ref fin Vec nsmul  f3ec396f033a: P2 M Global Theory One Map Ref fin Vec nsmul  f3ec396f033a
-- statement:
--   The P2 M Global Theory One Map Ref fin Vec nsmul  f3ec396f033a construction uses the P2 M Global Theory One Map Ref fin Vec nsmul  f3ec396f033a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeMarkingAdmissible.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeMarkingAdmissible.lean#L35-L36

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_e4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemLatGHat
import Definitions.hex_07.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeMarkingAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {W : HSp D}
  {ι : Dw.La →ₗ[𝓞 D.host.E] (Fin W.rank → D.host.E)} {h : GA D W}

theorem P2M_GlobalTheory_OneMapRef_finVec_nsmul__f3ec396f033a (n : ℕ) (a : Fin W.rank → D.host.E) : finVec W (n • a) = n • finVec W a := by sorry

alias «GlobalTheory».«OneMapRef».«finVec_nsmul'» := P2M_GlobalTheory_OneMapRef_finVec_nsmul__f3ec396f033a
