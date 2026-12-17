-- Prove2me | Theorems.hex_99.hex_4b.Thm_P2M_GlobalTheory_CompanionTheory_Ar_EtaleCoord_etale_eval_Hom_iff_int_1e73bbdb4f2d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_EtaleCoord_etale_eval_Hom_iff_int_1e73bbdb4f2d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:28.939118+00:00
-- url     : https://prove2.me/theorems/994bc708-1430-5918-a12d-3633daed0db2
-- title:
--   P2 M Global Theory Companion Theory Ar Etale Coord etale eval Hom iff int 1e73bbdb4f2d: P2 M Global Theory Companion Theory Ar Etale Coord etale eval Hom iff int 1e73bbdb4f2d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Etale Coord etale eval Hom iff int 1e73bbdb4f2d construction uses the P2 M Global Theory Companion Theory Ar Etale Coord etale eval Hom iff int 1e73bbdb4f2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EtalePolynomialBaseChangeIff.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EtalePolynomialBaseChangeIff.lean#L22-L52

import Mathlib
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CodimOneIntegralSubschemeDim
import Definitions.hex_c8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProductOfEach
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_84.hex_66.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_SheetUnsheet
import Definitions.hex_7c.hex_21.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Divisibility__PairingExists_c8dcba93bf06cf78
import Definitions.hex_51.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtalePolynomialSubstitution
import Definitions.hex_79.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EtalePolynomialBaseChangeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.Points GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjSpace GlobalTheory.CompanionTheory.Ar.BaseZ GlobalTheory.CompanionTheory.Ar.BGS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EtaleCoord

theorem P2M_GlobalTheory_CompanionTheory_Ar_EtaleCoord_etale_eval_Hom_iff_int_1e73bbdb4f2d : ∀ (k A : Type) [CommRing k] [CommRing A] (N : ℕ), (Int.castRingHom (Localization.Away (N : k))).Etale → ∀ (φ : k →+* A), IsUnit (N : A) → ∀ (D : ℕ) (x : Fin D → A), (MvPolynomial.eval₂Hom φ x).Etale ↔ (MvPolynomial.eval₂Hom (Int.castRingHom A) x).Etale := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«EtaleCoord».«etale_eval₂Hom_iff_int» := P2M_GlobalTheory_CompanionTheory_Ar_EtaleCoord_etale_eval_Hom_iff_int_1e73bbdb4f2d
