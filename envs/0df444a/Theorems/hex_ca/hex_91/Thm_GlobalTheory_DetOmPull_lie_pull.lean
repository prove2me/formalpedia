-- Prove2me | Theorems.hex_ca.hex_91.Thm_GlobalTheory_DetOmPull_lie_pull
-- name    : GlobalTheory.DetOmPull.lie_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:15:39.65362+00:00
-- url     : https://prove2.me/theorems/ca91e953-fd40-5cdf-92dc-21775ba61880
-- title:
--   Det Om Pull: lie pull
-- statement:
--   The Det Om Pull construction uses the lie pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetOmPullbackIso.lean#L39-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetOmPullbackIso.lean#L39-L70

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartLieBasisMatrices
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsRestrictAlongBaseChangeStatement
import Definitions.hex_74.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOmPullbackIso
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.DetOmPull
open GlobalTheory.FlagMod GlobalTheory.Reg

theorem GlobalTheory.DetOmPull.lie_pull {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} (X Z : GMod Xo c) (π : Z.X ⟶ X.X) (m : SABMap Z.t X.t π) (M : MChart X)
    (V : Z.X.Opens) (hV : IsAffineOpen V) (hVM : V ≤ π ⁻¹ᵁ M.U) :
    ∃ v₀ : Fin M.n → (Sp (DualNumber Γ(Z.X, V)) ⟶ Z.t.G.left),
      ∀ (R' : Type) [CommRing R'] (f : Γ(Z.X, V) →+* R') (t' : SAB H (Sp R'))
        (m' : SABMap t' Z.t (spMap f ≫ hV.fromSpec)), ∃ v' : Fin M.n → (epsR R' ⟶ t'.G),
          (∀ j, (v' j).left ≫ m'.φ = spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f) ≫ v₀ j) ∧ IsLieBasis v' ∧
            ∀ a j, IsLieComb (fun i => f (((M.ρ a).map (π.appLE M.U V hVM).hom) i j)) v' (v' j ≫ t'.act.act a) := by sorry
