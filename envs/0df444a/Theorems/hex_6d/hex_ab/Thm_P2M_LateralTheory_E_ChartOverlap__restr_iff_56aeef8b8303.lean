-- Prove2me | Theorems.hex_6d.hex_ab.Thm_P2M_LateralTheory_E_ChartOverlap__restr_iff_56aeef8b8303
-- name    : P2M_LateralTheory_E_ChartOverlap__restr_iff_56aeef8b8303
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:05.433982+00:00
-- url     : https://prove2.me/theorems/6dab2f7d-85f1-50c3-987b-21358aba7e94
-- title:
--   P2 M Lateral Theory E Chart Overlap  restr iff 56aeef8b8303: P2 M Lateral Theory E Chart Overlap  restr iff 56aeef8b8303
-- statement:
--   The P2 M Lateral Theory E Chart Overlap  restr iff 56aeef8b8303 construction uses the P2 M Lateral Theory E Chart Overlap  restr iff 56aeef8b8303 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartMapBase.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartMapBase.lean#L13-L42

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

theorem P2M_LateralTheory_E_ChartOverlap__restr_iff_56aeef8b8303 (B : Subalgebra A K) (t : K) (S : Subalgebra A K) {R W : Type} [CommRing R] [CommRing W]
    (eR : R ≃+* S) (eW : W ≃+* AdjoinInv B t) (res : R →+* W) (hc : ∀ r, ((eW (res r) : AdjoinInv B t) : K) = (eR r : K))
    (P : PrimeSpectrum W) (x : PrimeSpectrum S) :
    Restr B t (PrimeSpectrum.comap (eW.symm : AdjoinInv B t →+* W) P) S x ↔
      PrimeSpectrum.comap (eR : R →+* S) x = PrimeSpectrum.comap res P := by sorry

alias «LateralTheory».«E».«ChartOverlap₂».«restr_iff» := P2M_LateralTheory_E_ChartOverlap__restr_iff_56aeef8b8303
