-- Prove2me | Theorems.hex_c6.hex_b2.Thm_P2M_Formalism_MainNotions_N_Ln34_framepf_phi_coord__ed84419d0257
-- name    : P2M_Formalism_MainNotions_N_Ln34_framepf_phi_coord__ed84419d0257
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:07:51.209534+00:00
-- url     : https://prove2.me/theorems/c6b297b5-87e8-54ae-bfa0-7908e037e41a
-- title:
--   P2 M Formalism Main Notions N Ln34 framepf phi coord  ed84419d0257: P2 M Formalism Main Notions N Ln34 framepf phi coord  ed84419d0257
-- statement:
--   The P2 M Formalism Main Notions N Ln34 framepf phi coord  ed84419d0257 construction uses the P2 M Formalism Main Notions N Ln34 framepf phi coord  ed84419d0257 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfPhi.lean#L108-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfPhi.lean#L108-L125

import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8b.hex_4f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {T : LocLat G Qp LL O} (Bs : FramepfBas W T)

theorem P2M_Formalism_MainNotions_N_Ln34_framepf_phi_coord__ed84419d0257 (hT : IsCrys PD T.ρ) (c : ZMod n) {y : W.DD T}
    (hy : y ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))))
    (hΔ : ∀ δ ∈ W.DelF, W.γD T δ y = y) (hc : (letE c : LetA O n) • y = y) :
    ∃ a : Fin Bs.r → LetA O n, (∀ k, a k ∈ W.AΔ) ∧ (∀ k, (letE c : LetA O n) * a k = a k) ∧
      y = ∑ k, a k • W.φD T (Bs.b k) := by sorry

alias «Formalism».«MainNotions».«N».«Ln34».«framepf_phi_coordΔ» := P2M_Formalism_MainNotions_N_Ln34_framepf_phi_coord__ed84419d0257
