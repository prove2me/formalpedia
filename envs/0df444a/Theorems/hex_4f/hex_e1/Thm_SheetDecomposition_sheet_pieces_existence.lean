-- Prove2me | Theorems.hex_4f.hex_e1.Thm_SheetDecomposition_sheet_pieces_existence
-- name    : SheetDecomposition.sheet_pieces_existence
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:39.818014+00:00
-- url     : https://prove2.me/theorems/4fe1afd0-5548-5584-bf15-b84c4b29920a
-- title:
--   Sheet Decomposition: sheet pieces existence
-- statement:
--   The Sheet Decomposition construction uses the sheet pieces existence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/SheetPiecesExistence.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/SheetPiecesExistence.lean#L14-L16

import Definitions.hex_30.hex_6d.Def_Development_WeilBound_CoreStatements_VolumeEquality_PiecesOf
import Definitions.hex_1e.hex_29.Def_Development_WeilBound_CoreStatements_VolumeEquality_HolNull
import Definitions.hex_0c.hex_de.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeets
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
import Definitions.hex_58.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnif
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_77.hex_9a.Def_Development_WeilBound_CoreStatements_VolumeEquality_SheetPiecesExistence
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp MeasureTheory

theorem SheetDecomposition.sheet_pieces_existence : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) (II : IntersectionSystem) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : CMType H → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (Dc : ComponentData II (CMType H) K J Ω W) (Hd : HodgeData Dc) (S₀ : Finset ℕ) (Or : CptOrigin Y S₀ Dc Hd), Nonempty (Pieces Or) := by sorry
