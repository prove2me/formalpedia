-- Prove2me | Theorems.hex_74.hex_63.Thm_Formalism_L2_Col_Deco_Ok_replN
-- name    : Formalism.L2.Col.Deco.Ok.replN
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:59:53.973796+00:00
-- url     : https://prove2.me/theorems/746339f7-2d05-576d-a00e-b7f4cc04a8f1
-- title:
--   Ok: repl N
-- statement:
--   The Ok construction uses the repl N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1123-L1181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L1123-L1181

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.Deco.Ok.replN {d : Deco E n ST SG} (hd : d.Ok) {N' : Submodule (𝓞 E) (Sp E n)}
    (hlat : Submodule.IsLattice E N') (huni : IsUnimodular (hStd E n) N')
    (hST : ∀ Q : ST, SameAt Q.1 d.N N') (hSG : ∀ w : SG, SameAt w.1 d.N N') :
    ({ N := N', f := d.f, be := d.be } : Deco E n ST SG).Ok := by sorry
