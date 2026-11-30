-- Prove2me | Theorems.hex_5a.hex_4e.Thm_Formalism_L2_hecke_transport
-- name    : Formalism.L2.hecke_transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:32.136116+00:00
-- url     : https://prove2.me/theorems/5a4e4326-fd9c-5148-b555-fb9d768e19f1
-- title:
--   L2: hecke transport
-- statement:
--   The L2 construction uses the hecke transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverAct.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverAct.lean#L38-L47

import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.hecke_transport {μ μ' : D.what₂.Tup} {j j' : ℕ} (hμ : μ = μ') (hj : j = j')
    (a1 : 1 ≤ j) (a2 : j ≤ D.R.m) (b1 : 1 ≤ j') (b2 : j' ≤ D.R.m)
    (e : D.what₂.MtL μ j = D.what₂.MtL μ' j') (s : SplitPlace D.host.E)
    (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)) (k : ℕ) (x x' : D.what₂.MtL μ j) :
    (M μ' j' b1 b2).real (D.what₂.jMt μ' j' (cast e x')) =
        NG.tN (M μ' j' b1 b2).J s ϖ k ((M μ' j' b1 b2).real (D.what₂.jMt μ' j' (cast e x))) ↔
      (M μ j a1 a2).real (D.what₂.jMt μ j x') =
        NG.tN (M μ j a1 a2).J s ϖ k ((M μ j a1 a2).real (D.what₂.jMt μ j x)) := by sorry
