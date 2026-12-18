-- Prove2me | Theorems.hex_b3.hex_01.Thm_GlobalTheory_ConsWhole_lieW_pow_divP
-- name    : GlobalTheory.ConsWhole.lieW_pow_divP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:41:36.596812+00:00
-- url     : https://prove2.me/theorems/b30126dc-913b-5af4-a2a5-31d3a53ace19
-- title:
--   Cons Whole: lie W pow div P
-- statement:
--   The Cons Whole construction uses the lie W pow div P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantChainOfHyp.lean#L25-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantChainOfHyp.lean#L25-L46

import Mathlib
import Definitions.hex_96.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasChainW
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_bc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutes
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernModelRootConsistent
import Definitions.hex_ae.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantChainOfHyp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.HodgeTateGlobal
open GlobalTheory GlobalTheory.ConsWhole
variable {D : D7} {p : ℕ} [Fact p.Prime] {N : ℕ} {rk : Emb D p → ℕ} (M : DV.Mdl D p N rk)
  (rt : Bool × Rt D.what₂.Tau N → M.Z.LB)

theorem GlobalTheory.ConsWhole.lieW_pow_divP (hc : Comm M) (j : ℕ) (e : Fin (D.R.f * N) ≃ Rt D.what₂.Tau N)
    (V : Fin (D.R.f * N) → M.Z.VDiv)
    (he : ∀ l, M.Z.c1 (M.lieW.x l) = (if ((e l).2 : ℕ) < j then (1 : ℚ) else -1) • M.Z.c1 (rt (false, e l)) +
      M.Z.cD (V l)) (k : ℕ) (Q : M.Z.Ch) :
    M.Z.capDeg M.Z.divP ((∑ l, M.Z.c1 (M.lieW.x l) ^ k) * Q) =
      M.Z.capDeg M.Z.divP (evC M rt (∑ τ, (liePow (N := N) j k (Sum.inl τ) + liePow j k (Sum.inr τ))) * Q) := by sorry
