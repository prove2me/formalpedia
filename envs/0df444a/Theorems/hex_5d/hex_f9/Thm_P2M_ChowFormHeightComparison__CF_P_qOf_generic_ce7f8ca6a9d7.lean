-- Prove2me | Theorems.hex_5d.hex_f9.Thm_P2M_ChowFormHeightComparison__CF_P_qOf_generic_ce7f8ca6a9d7
-- name    : P2M_ChowFormHeightComparison__CF_P_qOf_generic_ce7f8ca6a9d7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:15:06.373189+00:00
-- url     : https://prove2.me/theorems/5df94fcb-05f8-5605-be14-55557410199f
-- title:
--   P2 M Chow Form Height Comparison  CF P q Of generic ce7f8ca6a9d7: P2 M Chow Form Height Comparison  CF P q Of generic ce7f8ca6a9d7
-- statement:
--   The P2 M Chow Form Height Comparison  CF P q Of generic ce7f8ca6a9d7 construction uses the P2 M Chow Form Height Comparison  CF P q Of generic ce7f8ca6a9d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L246-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L246-L250

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}
variable [IsIntegral Z]

theorem P2M_ChowFormHeightComparison__CF_P_qOf_generic_ce7f8ca6a9d7 {U : Z.Opens} (hU : IsAffineOpen U) (hz : genericPoint Z ∈ U) : qOf hU hz = ⊥ := by sorry

alias «ChowFormHeightComparison₂».«CF».«P».«qOf_generic» := P2M_ChowFormHeightComparison__CF_P_qOf_generic_ce7f8ca6a9d7
