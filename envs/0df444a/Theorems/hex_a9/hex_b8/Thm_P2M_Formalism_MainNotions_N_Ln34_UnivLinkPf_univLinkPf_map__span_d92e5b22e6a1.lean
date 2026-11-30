-- Prove2me | Theorems.hex_a9.hex_b8.Thm_P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map__span_d92e5b22e6a1
-- name    : P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map__span_d92e5b22e6a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:32:42.411794+00:00
-- url     : https://prove2.me/theorems/a9b8cd80-def2-559b-bef4-e35653011579
-- title:
--   P2 M Formalism Main Notions N Ln34 Univ Link Pf univ Link Pf map  span d92e5b22e6a1: P2 M Formalism Main Notions N Ln34 Univ Link Pf univ Link Pf map  span d92e5b22e6a1
-- statement:
--   The P2 M Formalism Main Notions N Ln34 Univ Link Pf univ Link Pf map  span d92e5b22e6a1 construction uses the P2 M Formalism Main Notions N Ln34 Univ Link Pf univ Link Pf map  span d92e5b22e6a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfA.lean#L73-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPfA.lean#L73-L88

import Definitions.hex_c6.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionFree
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_0e.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UnivLinkPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)

theorem P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map__span_d92e5b22e6a1 (h1 : IsCrys PD T₁.ρ) (h2 : IsCrys PD T₂.ρ) (c : ZMod n) {x : W.DD T₁}
    (hx : x ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T₁ (W.Nl T₁ c)) : W.map F x ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T₂ (W.Nl T₂ c) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«UnivLinkPf».«univLinkPf_map_φspan» := P2M_Formalism_MainNotions_N_Ln34_UnivLinkPf_univLinkPf_map__span_d92e5b22e6a1
