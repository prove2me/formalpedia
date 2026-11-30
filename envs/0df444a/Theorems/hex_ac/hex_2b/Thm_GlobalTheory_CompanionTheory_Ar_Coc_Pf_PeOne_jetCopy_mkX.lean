-- Prove2me | Theorems.hex_ac.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Coc_Pf_PeOne_jetCopy_mkX
-- name    : GlobalTheory.CompanionTheory.Ar.Coc.Pf.PeOne.jetCopy_mkX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:53:08.190924+00:00
-- url     : https://prove2.me/theorems/ac2b4bd5-3236-5258-bee5-ac6d0bcd4ac3
-- title:
--   Pe One: jet Copy mk X
-- statement:
--   The Pe One construction uses the jet Copy mk X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermFrobeniusTorsionSection.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GermFrobeniusTorsionSection.lean#L26-L30

import Mathlib
import Definitions.hex_65.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JetLeftMem
import Definitions.hex_3c.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermFrobeniusTorsionJetStatement
import Definitions.hex_f4.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermFrobeniusTorsionSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Coc GlobalTheory.CompanionTheory.Ar.Coc.Pf GlobalTheory.CompanionTheory.Ar.Coc.Pf.PeOne

theorem GlobalTheory.CompanionTheory.Ar.Coc.Pf.PeOne.jetCopy_mkX {S : Type} [CommRing S] {d n : ℕ} (m : ℕ) (i : Fin n) (j : Fin d) :
    jetCopy (S := S) d m i (Ideal.Quotient.mk _ (MvPolynomial.X ((0 : Fin 1), j))) =
      Ideal.Quotient.mk _ (MvPolynomial.X (i, j)) := by sorry
