-- Prove2me | Theorems.hex_75.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Ref_exists_isPhiAt
-- name    : GlobalTheory.CompanionTheory.Ar.Ref.exists_isPhiAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:04:39.906699+00:00
-- url     : https://prove2.me/theorems/753e2182-883d-541d-a07f-d9b2574f0288
-- title:
--   Ref: exists is Phi At
-- statement:
--   The Ref construction uses the exists is Phi At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsIntIffOfNatural.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsIntIffOfNatural.lean#L30-L45

import Mathlib
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_7b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFiniteExtAllModelsUniformised
import Definitions.hex_34.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TypingsAgree
import Definitions.hex_c3.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsIntIffOfNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ref
open NumberField IsDedekindDomain IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Ref.exists_isPhiAt {la : HeightOneSpectrum (𝓞 c.F)} {T : CDVR} {io : c.F →+* T.Fr} {e : ℕ}
    (ho : OverLa la T.V io e) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1)
    (P : PELUnif (maximalIdeal T.V) I.G) (hP : P.TorsionIso) : ∃ t, IsPhiAt Xo c la T io y t := by sorry
