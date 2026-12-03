-- Prove2me | Theorems.hex_56.hex_6a.Thm_P2M_GlobalTheory_Adelic_LinSys_eval__coords_eq_zero_70e9d15766ff
-- name    : P2M_GlobalTheory_Adelic_LinSys_eval__coords_eq_zero_70e9d15766ff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:11:56.044815+00:00
-- url     : https://prove2.me/theorems/566aacc1-55d5-5cf7-97da-879a4f16f375
-- title:
--   P2 M Global Theory Adelic Lin Sys eval  coords eq zero 70e9d15766ff: P2 M Global Theory Adelic Lin Sys eval  coords eq zero 70e9d15766ff
-- statement:
--   The P2 M Global Theory Adelic Lin Sys eval  coords eq zero 70e9d15766ff construction uses the P2 M Global Theory Adelic Lin Sys eval  coords eq zero 70e9d15766ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemSubPtsCutBaseChangeIff.lean#L225-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemSubPtsCutBaseChangeIff.lean#L225-L231

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal)
open GlobalTheory.Adelic.LinSys
variable {k : Type} [Field k] (S : LinSys k)

theorem P2M_GlobalTheory_Adelic_LinSys_eval__coords_eq_zero_70e9d15766ff {K : Type} [Field K] (x : Sp K ⟶ S.Y) {g : MvPolynomial (Fin S.N) k}
    (hg : g ∈ S.imageIdeal) : eval₂ (S.baseHom x) (S.coords x) g = 0 := by sorry

alias «GlobalTheory».«Adelic».«LinSys».«eval₂_coords_eq_zero» := P2M_GlobalTheory_Adelic_LinSys_eval__coords_eq_zero_70e9d15766ff
