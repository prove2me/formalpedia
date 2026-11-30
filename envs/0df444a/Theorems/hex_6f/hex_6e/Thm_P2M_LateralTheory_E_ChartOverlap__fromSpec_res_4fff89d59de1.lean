-- Prove2me | Theorems.hex_6f.hex_6e.Thm_P2M_LateralTheory_E_ChartOverlap__fromSpec_res_4fff89d59de1
-- name    : P2M_LateralTheory_E_ChartOverlap__fromSpec_res_4fff89d59de1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:04.670141+00:00
-- url     : https://prove2.me/theorems/6f6e266c-05ed-5693-b146-87a7b80b0240
-- title:
--   P2 M Lateral Theory E Chart Overlap  from Spec res 4fff89d59de1: P2 M Lateral Theory E Chart Overlap  from Spec res 4fff89d59de1
-- statement:
--   The P2 M Lateral Theory E Chart Overlap  from Spec res 4fff89d59de1 construction uses the P2 M Lateral Theory E Chart Overlap  from Spec res 4fff89d59de1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartMapBase.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartMapBase.lean#L49-L52

import Definitions.hex_69.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_ChartsGeomVpaPf
import Definitions.hex_6b.hex_d1.Def_Development_EtaleCohomology_EtaleSheaves_ChartMapBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.StdChartsProof
  LateralTheory.E.ChartsGeom_vpaPf
open LateralTheory LateralTheory.E LateralTheory.E.ChartOverlap₂
set_option linter.unusedSectionVars false
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

theorem P2M_LateralTheory_E_ChartOverlap__fromSpec_res_4fff89d59de1 {Z : Scheme.{0}} {U W : Z.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ U)
    (P : PrimeSpectrum Γ(Z, W)) :
    hU.fromSpec.base (PrimeSpectrum.comap (Z.presheaf.map (homOfLE h).op).hom P) = hW.fromSpec.base P := by sorry

alias «LateralTheory».«E».«ChartOverlap₂».«fromSpec_res» := P2M_LateralTheory_E_ChartOverlap__fromSpec_res_4fff89d59de1
