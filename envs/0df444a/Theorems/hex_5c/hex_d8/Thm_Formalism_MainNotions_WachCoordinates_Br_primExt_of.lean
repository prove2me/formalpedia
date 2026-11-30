-- Prove2me | Theorems.hex_5c.hex_d8.Thm_Formalism_MainNotions_WachCoordinates_Br_primExt_of
-- name    : Formalism.MainNotions.WachCoordinates.Br.primExt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:38.289149+00:00
-- url     : https://prove2.me/theorems/5cd84ab2-8b72-5bcc-b26b-1148692b1085
-- title:
--   Br: prim Ext of
-- statement:
--   The Br construction uses the prim Ext of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L608-L626
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L608-L626

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}

theorem Formalism.MainNotions.WachCoordinates.Br.primExt_of [IsDomain O] (Q : LocalWachInputs W I) (hH : HodgeExact PD LL O) {j Gp S η h rr : ℕ}
    {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (hC : CutsOK n j ty cuts arcLen) (hS : SizesOK (gPar Gp S η) S h ty)
    (hK : ∀ i, JumpsAtE PD T W.emb i ((ty i).win Gp S η))
    {C : Coord W I T} {C₀ : Coord W I W.one} (R : RealExt C C₀) (hE : R.Exact)
    (hses : IsSESLat (Qp := Qp) R.ι R.π) (hY : CrysLat PD R.Y) (e₀ : C₀.V)
    (hlift : ∀ c ∈ cuts, (R.ext hE).Lift e₀ c rr) :
    Formalism.ExponentWindows.E.PrimExt (R.ext hE) e₀ (cutsOf hC) j Gp rr
      (Formalism.ExponentWindows.E.HArc (gPar Gp S η) Gp S η (kdOf ty) (bbOf ty)) := by sorry
