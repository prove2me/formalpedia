-- Prove2me | Theorems.hex_86.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Fl_DSplit_sesq_sum_right
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.DSplit.sesq_sum_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T18:32:46.011869+00:00
-- url     : https://prove2.me/theorems/8648956e-bac4-5698-a601-f2ee90ecdf02
-- title:
--   DSplit: sesq sum right
-- statement:
--   The DSplit construction uses the sesq sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PurePeriodLocalBasisExists.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PurePeriodLocalBasisExists.lean#L65-L68

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_c4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsIntegralPosDefPerturbationStatement
import Definitions.hex_cf.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormStableStatement
import Definitions.hex_84.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NegDefBlockOfPosDefStatement
import Definitions.hex_52.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsOrthogonalLocalBasisStatement
import Definitions.hex_d0.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDeterminantBoundStatement
import Definitions.hex_50.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramSignatureOrthogonalSplitStatement
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_de.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PeriodGramHermitianSignatureStatement
import Definitions.hex_bf.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicLogIdealMaxElementStatement
import Definitions.hex_8e.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PurePeriodLocalBasisExists
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Fl_LocR_sesq_sum_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.DSplit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.DSplit.sesq_sum_right (D : Datum H) {J : Type} (s : Finset J) (f : J → D.La) (y : D.La) :
    sesq D y (∑ m ∈ s, f m) = ∑ m ∈ s, sesq D y (f m) := by sorry
