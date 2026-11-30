-- Prove2me | Theorems.hex_95.hex_ae.Thm_P2M_LateralTheory_E_ChartOverlap__chartMap_base_f0e6101884be
-- name    : P2M_LateralTheory_E_ChartOverlap__chartMap_base_f0e6101884be
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:58.621494+00:00
-- url     : https://prove2.me/theorems/95aef142-e7f9-58d2-a59e-c22ce0fa4544
-- title:
--   P2 M Lateral Theory E Chart Overlap  chart Map base f0e6101884be: P2 M Lateral Theory E Chart Overlap  chart Map base f0e6101884be
-- statement:
--   The P2 M Lateral Theory E Chart Overlap  chart Map base f0e6101884be construction uses the P2 M Lateral Theory E Chart Overlap  chart Map base f0e6101884be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartMapBase.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartMapBase.lean#L44-L47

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

theorem P2M_LateralTheory_E_ChartOverlap__chartMap_base_f0e6101884be {Z : Scheme.{0}} {U : Z.Opens} (hU : IsAffineOpen U) (φ : Γ(Z, U) →+* K)
    (hi : Function.Injective φ) (B : Subalgebra A K) (hr : φ.range = B.toSubring) (x : PrimeSpectrum B) :
    (chartMap hU φ hi B hr).base x =
      hU.fromSpec.base (PrimeSpectrum.comap (chartEquiv φ hi B hr : Γ(Z, U) →+* B) x) := by sorry

alias «LateralTheory».«E».«ChartOverlap₂».«chartMap_base» := P2M_LateralTheory_E_ChartOverlap__chartMap_base_f0e6101884be
