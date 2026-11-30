-- Prove2me | Theorems.hex_74.hex_63.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jet_map_minor_product
-- name    : Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jet_map_minor_product
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:24:24.979845+00:00
-- url     : https://prove2.me/theorems/7463ef83-0cec-4eb0-8a98-6b93a22b3e58
-- title:
--   One Letter Jet Kernel: jet map minor product
-- statement:
--   The One Letter Jet Kernel construction uses the jet map minor product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L512-L530
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/OneLetterJetKernel.lean#L512-L530

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
variable (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]

theorem Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.jet_map_minor_product (nu : YoungDiagram) (hp : ∀ c : Fin (nu.rowLen 0), nu.colLen c ≤ N0)
    (I : product_zeroth_first_parts.ColChoice N1 (fun _ : ZMod 1 => nu)) :
    psi1 N0 N1 l (product_zeroth_first_parts.Gxz N0 N1 (fun _ : ZMod 1 => nu) I) =
      MvPolynomial.map (MvPolynomial.rename (frIdx1 N0) : MvPolynomial (Fin N0 × Fin N0) ℂ_[l] →ₐ[ℂ_[l]]
        MvPolynomial (ZMod 1 × ℕ × Fin N0) ℂ_[l]).toRingHom
        (minorProd (fun (i : Fin N0) (b : Fin N1) =>
            (∑ a : Fin N0, MvPolynomial.C (MvPolynomial.X (i, a)) * MvPolynomial.X (a, b) :
              MvPolynomial (Fin N0 × Fin N1) (MvPolynomial (Fin N0 × Fin N0) ℂ_[l])))
          (fun c : Fin (nu.rowLen 0) => nu.colLen c) hp (fun c => ⇑(I default c))) := by sorry
