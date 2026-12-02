-- Prove2me | Theorems.hex_59.hex_3e.Thm_GlobalTheory_dataX_lattice_eq_smul_of_le
-- name    : GlobalTheory.dataX_lattice_eq_smul_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:24:54.761548+00:00
-- url     : https://prove2.me/theorems/593e3a98-8f6e-5a40-a0bb-64984c4dba30
-- title:
--   Global Theory: data X lattice eq smul of le
-- statement:
--   The Global Theory construction uses the data X lattice eq smul of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LatticeEqSpanHostIdealSmul.lean#L14-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LatticeEqSpanHostIdealSmul.lean#L14-L32

import Mathlib
import Definitions.hex_84.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRankOneCuspLatticeDataOfPrincipal
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_16.hex_69.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmLieStatementsIffLibrary
import Definitions.hex_9f.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM
open GlobalTheory
open GlobalTheory

theorem GlobalTheory.dataX_lattice_eq_smul_of_le {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
    (X : DataX E r) (𝔄 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (hone : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) X.ξ0 * 𝔄 * conjFrac 𝔄 *
      (differentIdeal ℤ (𝓞 E) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) = 1)
    (hle : (𝔄 : Submodule (𝓞 E) E) • X.L' ≤ X.Λ) :
    X.Λ = (𝔄 : Submodule (𝓞 E) E) • X.L' := by sorry
