-- Prove2me | Theorems.hex_8a.hex_5b.Thm_GlobalTheory_NormSum_VacInt_om_vac_of_ideles
-- name    : GlobalTheory.NormSum.VacInt.om_vac_of_ideles
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:43:38.725863+00:00
-- url     : https://prove2.me/theorems/8a5b8e82-4d1b-4198-9445-2b97da381627
-- title:
--   Vac Int: om vac of ideles
-- statement:
--   The Vac Int construction uses the om vac of ideles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Hilbert90IntegralIdelesOfMovedPrimes.lean#L550-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/Hilbert90IntegralIdelesOfMovedPrimes.lean#L550-L563

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
open Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a d : ℕ} {e0 : VC D a d → ℂ}

theorem GlobalTheory.NormSum.VacInt.om_vac_of_ideles (he : e0 ∈ Th D (tor0 D cc δ) (stdL D a) (stdL D d)) (hT : e0 ∈ TT D (tor0 D cc δ) a d)
    (W : WeilO D cc δ a d e0) {k : GA D a} {k' : GA D d} (hk : IntG D (k : GL (Fin a) (AE D)))
    (hk' : IntG D (k' : GL (Fin d) (AE D))) (x x' : (AE D)ˣ)
    (h2 : ∀ q : ℕ, q.Prime → InertQ D q → ZeroAt D q ((x : AE D) - 1))
    (h2' : ∀ q : ℕ, q.Prime → InertQ D q → ZeroAt D q ((x' : AE D) - 1))
    (h3 : x = Matrix.GeneralLinearGroup.det (part D (fun q => ¬ InertQ D q) k : GL (Fin a) (AE D)) * sgU D x)
    (h3' : x' = Matrix.GeneralLinearGroup.det (part D (fun q => ¬ InertQ D q) k' : GL (Fin d) (AE D)) * sgU D x') :
    W.Om k k' e0 = ((W.chV.f x' ^ W.ep * W.chV'.f x ^ W.ep' : ℂˣ) : ℂ) • e0 := by sorry
