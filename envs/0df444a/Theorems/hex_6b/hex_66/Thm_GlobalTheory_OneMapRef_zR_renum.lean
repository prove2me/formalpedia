-- Prove2me | Theorems.hex_6b.hex_66.Thm_GlobalTheory_OneMapRef_zR_renum
-- name    : GlobalTheory.OneMapRef.zR_renum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:19:57.847486+00:00
-- url     : https://prove2.me/theorems/6b66b886-0449-53f2-9572-cd7ed715df1a
-- title:
--   One Map Ref: z R renum
-- statement:
--   The One Map Ref construction uses the z R renum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymplecticBasesMatched.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymplecticBasesMatched.lean#L76-L89

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymplecticBasesMatched
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g g' : ℕ} {X' X : Data E r}

theorem GlobalTheory.OneMapRef.zR_renum (h : SameSp X' X) {bas' : (Fin g' ⊕ Fin g' → ℤ) ≃ₗ[ℤ] X'.Λ} {idx' : Fin g' ≃ X'.Ψ × Fin r}
    {idx : Fin g ≃ X.Ψ × Fin r} (hs' : IsSympl X' bas')
    {x : Frame X'.Ψ r} (hxd : x ∈ X'.dom) (q : Fin g' ≃ Fin g)
    (hpv : ∀ v, renum q (pv X idx (castFr h.psi x) v) = pv X' idx' x v) {n : ℕ} (v : Ker.WR X' n) (k : Fin n) :
    renum q (Ker.zR X idx (castFr h.psi x) (fun τ => v ⟨τ.1, h.psi.ge τ.2⟩) k) = Ker.zR X' idx' x v k := by sorry
