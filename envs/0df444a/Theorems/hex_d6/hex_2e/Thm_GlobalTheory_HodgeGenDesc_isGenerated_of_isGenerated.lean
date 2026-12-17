-- Prove2me | Theorems.hex_d6.hex_2e.Thm_GlobalTheory_HodgeGenDesc_isGenerated_of_isGenerated
-- name    : GlobalTheory.HodgeGenDesc.isGenerated_of_isGenerated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:20:51.208609+00:00
-- url     : https://prove2.me/theorems/d62ef595-1504-510f-9f27-6ffffa721ac6
-- title:
--   Hodge Gen Desc: is Generated of is Generated
-- statement:
--   The Hodge Gen Desc construction uses the is Generated of is Generated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeBundleGeneratedOfModelIso.lean#L141-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeBundleGeneratedOfModelIso.lean#L141-L158

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_b1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModification
import Definitions.hex_2e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianExtensionNormalModel
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeBundleGeneratedOfModelIso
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models GlobalTheory.CechPic
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HodgeGenDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {R : Type} [CommRing R] {ω : R →+* c.F}

theorem GlobalTheory.HodgeGenDesc.isGenerated_of_isGenerated (hω : IsDedFrac ω) (Y C : Model Xo c ω) {g N : ℕ}
    (hY : GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega Y.t.G) g) (hC : GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega C.t.G) g)
    (h : IsGenerated (lbPow (hodge C.t.G g) N)) : IsGenerated (lbPow (hodge Y.t.G g) N) := by sorry
