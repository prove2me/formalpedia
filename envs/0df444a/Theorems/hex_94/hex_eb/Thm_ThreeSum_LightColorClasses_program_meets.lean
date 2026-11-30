-- Prove2me | Theorems.hex_94.hex_eb.Thm_ThreeSum_LightColorClasses_program_meets
-- name    : ThreeSum.LightColorClasses.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:59:04.785881+00:00
-- url     : https://prove2.me/theorems/94eb64cc-d0c4-4341-805a-ca3ef61118a3
-- title:
--   Light Color Classes: program meets
-- statement:
--   The Light Color Classes construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightColorClasses.lean#L141-L154
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightColorClasses.lean#L141-L154

import Definitions.hex_c3.hex_77.Def_Submission_ThreeSum_LightColorArray
import Definitions.hex_07.hex_d4.Def_Submission_ThreeSum_ColorClassLists
import Definitions.hex_0a.hex_bc.Def_Submission_ThreeSum_LightColorClasses
import Theorems.hex_f4.hex_98.Thm_ThreeSum_LightClassFilter_program_meets
import Theorems.hex_09.hex_ec.Thm_ThreeSum_LightColorArray_program_meets
import Theorems.hex_47.hex_ce.Thm_ThreeSum_LightColorIndex_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightColorClasses
open Light ColorClassLists
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ThreeSum.LightColorClasses.program_meets {src n W colors dst0 dst1 dst2 work U : ℕ} {μ : ℕ → ℤ}
    (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ 2^W)
    (hsrc : src+n ≤ colors) (hcolors : colors+n ≤ dst0)
    (h0 : dst0+(n+1) ≤ dst1) (h1 : dst1+(n+1) ≤ dst2) (h2 : dst2+(n+1) ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (hU : (U : ℤ) ≤ lim.word)
    (hd : d+W+3 ≤ lim.depth) (hread : Seg μ src (List.ofFn x))
    (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,n,W,p.1.1.val,p.1.2.val,(p.2 (false,false)).val,
      (p.2 (false,true)).val,(p.2 (true,false)).val,(p.2 (true,true)).val,
      colors,dst0,dst1,dst2,work] μ (time W n)
      (fun _ ν => Output p x μ ν colors dst0 dst1 dst2) := by sorry
